/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineGroundFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFreeDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineSquareHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSingular
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces

/-! Descent of the entire smaller-image single-line presentation.
The Hessian kernels descend the free space. The intrinsic polar flag
then recovers all nine coordinates and the four-variable residual. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.FiveSingleLine

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

/-- For a descended free space, the larger descended kernels form an
original polar flag with the same geometric cuts. -/
theorem geometricFrame_polarFlag (F : Poly K n) (G : Poly (Alg K) 4) (cubic : G.IsHomogeneous 3)
    (L : Vec (Alg K) n →ₗ[Alg K] Vec (Alg K) 5 × Vec (Alg K) 4)
    (sur : Function.Surjective L)
    (form : ∀ v,eval v (geometric F)=dot (L v).1 (ternarySquareCentreMap (Fin.tail (L v).2))+eval (L v).2 G)
    (S : Submodule K (Vec K n)) (kernel : ∀ v,v∈baseSpace S ↔ (L v).2=0) :
    ∃ R T,SingleLinePolarFlag F S R T ∧
      (∀ v,v∈baseSpace R ↔ Fin.tail (L v).2=0) ∧
      (∀ v,v∈baseSpace T ↔ (L v).2 1=0 ∧ (L v).2 2=0) := by
  obtain ⟨R,T,radical,axis,subR,subT,dimS,dimR,dimT,shift,van⟩ :=
    groundPolarFlag F G cubic L sur form S kernel
  let M := fiveSingleLineNormal G cubic
  have rep (v) : eval v (geometric F)=dot (L v).1 (M.mapValue (L v).2)+eval (L v).2 M.residual := by
    rw [fiveSingleLineNormal_value];exact form v
  refine ⟨R,T,⟨dimS,dimR,dimT,subR,subT,?_,shift,van⟩,radical,axis⟩
  intro h hh
  let ι := algebraMap K (Alg K)
  let v := extendVec ι h
  have hv : v∈baseSpace S := Submodule.subset_span ⟨h,hh,rfl⟩
  have singular := M.singular_of_normalZero L rep v ((kernel v).mp hv)
  have back (P : Poly K n) (zero : eval v (geometric P)=0) : eval h P=0 := by
    apply ι.injective
    rw [map_zero]
    exact (MvPolynomial.map_eval ι h P).trans zero
  refine ⟨back F singular.1,fun j ↦ back (pderiv j F) ?_⟩
  simpa only [geometric,pderiv_map] using singular.2 j

/-- The residual of any ground presentation is nonsingular on the
radical axis in singular codimension three. A singular residual there
would make the entire ground three-normal kernel geometrically singular. -/
theorem groundResidual_nonsingular (F : Poly K n) (hom : F.IsHomogeneous 3)
    (cod : singularCodim F 3) (G : Poly K 4) (cubic : G.IsHomogeneous 3)
    (L : Vec K n →ₗ[K] Vec K 5 × Vec K 4) (sur : Function.Surjective L)
    (form : ∀ v,eval v F=dot (L v).1 (ternarySquareCentreMap (Fin.tail (L v).2))+eval (L v).2 G) :
    Pi.single 0 1∉singularCone G := by
  intro bad
  let N := (LinearMap.snd K (Vec K 5) (Vec K 4)).comp L
  let P := (LinearMap.funLeft K K Fin.succ).comp N
  have onto : Function.Surjective P := by
    intro z
    obtain ⟨v,hv⟩ := sur (0,Fin.cons 0 z)
    exact ⟨v,by change Fin.tail (L v).2=z;rw [hv,Fin.tail_cons]⟩
  have badGrad : gradientAt G (Pi.single 0 1)=0 := funext bad.2
  have singular (v : Vec K n) (hv : v∈P.ker) : v∈singularCone F := by
    apply (cubicHessian_self_zero_iff hom v).mp
    have grad : gradientAt F v=0 := by
      funext j
      have val := axisPolar cubic L form v (Pi.single j 1) hv
      rw [eval_polar_eq_dot_gradient,eval_polar_eq_dot_gradient,badGrad] at val
      simpa [dot,Pi.single_apply] using val
    rw [cubicHessian_mul_self hom,grad,smul_zero]
  have contained : (baseSpace P.ker : Set _)⊆singularCone (geometric F) := by
    intro v hv
    refine ⟨baseSpace_vanishesOn P.ker F (fun h hh ↦ (singular h hh).1) v hv,fun j ↦ ?_⟩
    simpa only [geometric,pderiv_map] using
      baseSpace_vanishesOn P.ker (pderiv j F) (fun h hh ↦ (singular h hh).2 j) v hv
  obtain ⟨d,dim,eq⟩ := cod
  have lower := affineDim_mono contained
  rw [subspace_affineDim,baseSpace_finrank,dim] at lower
  have le : finrank K P.ker≤d := by exact_mod_cast lower
  have rk := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rk
  omega

/-- The five standard quadrics, their independent linear coefficients
and the nonsingular residual all admit a presentation over the original
field of characteristic zero. -/
theorem radicalModel_descend (F : Poly K n) (hom : F.IsHomogeneous 3)
    (cod : singularCodim F 3) (model : fiveSingleLineRadicalModel (geometric F)) :
    fiveSingleLineRadicalModel F := by
  have eff := (effective_baseChange (E:=Alg K) F).symm.trans (fiveSingleLineRadicalModel_effective model)
  obtain ⟨G,cubic,smooth,L,sur,form⟩ := model
  obtain ⟨S,kernel⟩ := freeSpace_descent F hom G cubic smooth L sur form
  obtain ⟨R,T,flag,_,_⟩ := geometricFrame_polarFlag F G cubic L sur form S kernel
  obtain ⟨G₀,L₀,cubic₀,sur₀,form₀,_,_,_⟩ := groundPresentation F hom eff flag
  exact ⟨G₀,cubic₀,groundResidual_nonsingular F hom cod G₀ cubic₀ L₀ sur₀ form₀,L₀,sur₀,form₀⟩

end DimensionGrowth.FiveSingleLine
