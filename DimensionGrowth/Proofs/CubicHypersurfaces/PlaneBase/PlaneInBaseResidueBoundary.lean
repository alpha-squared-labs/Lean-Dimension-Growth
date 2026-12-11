/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReducedEffectiveDimension
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.ReducedCubicResidueQuotient
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseMarkedHyperplane
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicHyperplaneGauss
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import Mathlib.Algebra.MvPolynomial.Funext

/-! The reduced boundary cubic in two or three essential variables over
the original residue field. Only the marked hyperplane needs to descend. -/
public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

/-- Every ground frame of the actual Hessian-rank-dropping hyperplane
yields an essential squarefree binary or ternary cubic over the residue
field. The polynomial identity holds over all extensions of that field. -/
theorem planeBase_residueBoundary {k : Type} [Field k] [Fintype k] (F : Poly k 8)
    (char : 3<ringChar k) (hom : F.IsHomogeneous 3) (cod : singularCodim F 3)
    (shape : geomNormal F 4 4 fun M ↦ containsPlane M.base) :
    ∃ H : Submodule k (Vec k 8),finrank k H=7 ∧
      (∀ x,x∈baseSpace H ↔ (hessian (geometric F) x).rank≤5) ∧
      (∀ x,x∉baseSpace H → (hessian (geometric F) x).rank=8) ∧
      ∀ b : Basis (Fin 7) k H,∃ (m : ℕ) (C : Poly k m) (Q : Vec k 7 →ₗ[k] Vec k m)
        (S : Vec k m →ₗ[k] Vec k 7), (m=2 ∨ m=3) ∧ (∀ z,Q (S z)=z) ∧
        linearPullback (frameEmbedding b) F=linearPullback Q C ∧
        C.IsHomogeneous 3 ∧ Squarefree (geometric C) ∧ effective C=m := by
  let K := Alg k
  have high := char.trans_eq (Algebra.ringChar_eq k (Alg k))
  have nz (i : ℕ) (lo : 0 < i) (hi : i≤3) : (i:K)≠0 := fun zero ↦
    (hi.trans_lt high).not_ge (Nat.le_of_dvd lo ((ringChar.spec K i).mp zero))
  let : NeZero (2:Alg k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:Alg k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  obtain ⟨H,dim,marked,outside,which⟩ := planeBase_groundHyperplane F hom shape
  refine ⟨H,by omega,marked,outside,?_⟩
  intro b
  let P := linearPullback (frameEmbedding b) F
  let T := ((frameEmbedding b).toMatrix'.map (algebraMap k K)).mulVecLin
  obtain ⟨inj,img⟩ := frameEmbedding_baseChange b
  change Function.Injective T at inj
  change T.range=baseSpace H at img
  have gp : geometric P=linearPullback T (geometric F) := linearPullback_baseChange _ _ _
  obtain ⟨d,dimension,size⟩ := cod
  obtain rfl : d=4 := by omega
  have points := cubicHyperplane_singularBound (e:=4) (hom.map _) (dimAtMost_of_affineDim_le _ dimension.le) T inj (by decide)
  have small := affineDim_le_of_dimAtMost points
  change affineDim (singularCone (linearPullback T (geometric F)))≤(5:ℕ) at small
  rw [←gp] at small
  have ph : P.IsHomogeneous 3 := homogeneous_linearPullback _ hom
  obtain ⟨red,lower⟩ := cubic_reducedEffective_of_singularBound (n:=7) (d:=5) (ph.map _) small (by decide)
  obtain ⟨M,⟨L,onto,form⟩,plane⟩ := shape
  obtain ⟨y,e,ny,values⟩ := (quaternaryPlaneBase_fullSystem M).mp plane
  let N := ((LinearMap.snd K (Vec K 4) (Vec K 4)).comp L).comp T
  have markedN (z) : N z∈y.ker := (which M L onto form y e ny values (T z)).mp (img ▸ LinearMap.mem_range_self T z)
  have yd := Module.Dual.finrank_ker_add_one_of_ne_zero ny
  rw [Module.finrank_fin_fun] at yd
  change finrank K y.ker+1=4 at yd
  let c := finBasisOfFinrankEq K y.ker (show finrank K y.ker=3 by omega)
  let A := c.equivFun.toLinearMap.comp (N.codRestrict y.ker markedN)
  let U := frameEmbedding c
  have inv (z) : U (A z)=N z := congrArg Subtype.val (c.equivFun.symm_apply_apply (⟨N z,markedN z⟩ : y.ker))
  have restriction : geometric P=linearPullback A (linearPullback U M.residual) := MvPolynomial.funext fun z ↦ by
    rw [gp,eval_linearPullback,form]
    change dot (L (T z)).1 (M.mapValue (L (T z)).2)+_=_
    rw [values,show y (L (T z)).2=0 from markedN z,zero_smul,
      eval_linearPullback,eval_linearPullback,inv]
    simp [dot,N]
  have upper : effective (geometric P)≤3 := restriction ▸ effective_pullback_le A _
  have same := effective_baseChange (E:=K) P
  change effective (geometric P)=effective P at same
  change 7-5≤effective (geometric P) at lower
  rw [same] at lower upper
  obtain ⟨C,Q,S,split,eq,eff,hC,sq⟩ := reducedCubic_residueQuotient char ph red rfl
  exact ⟨effective P,C,Q,S,by omega,split,eq,hC,sq,eff⟩

end DimensionGrowth
