/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSingleFactorRows
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSingleFactorDescent
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularFactorCoordinates
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricGroundFlagRows
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryQuotientFieldModel
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames

/-! A descended span and any additional common hyperplane determine the
full single-flag row in the exceptional ten-variable stratum. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem quadricSingleFactorIntrinsic_rows (gauss : Claim.quadraticAndScalarSums) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
      3<Fintype.card k → ∀ (F : Poly k 10), F.IsHomogeneous 3 → effective F=10 →
      ∀ (H U : Submodule k (Vec k 10)) (A J : Submodule (Alg k) (Vec (Alg k) 10)),
      normalFlag (geometric F) A (baseSpace U) (baseSpace H) 4 → finrank (Alg k) (baseSpace U)+3=10 →
      finrank (Alg k) A=3 → finrank (Alg k) J+1=10 →
      (∃ d∈baseSpace U, ∃ x∈baseSpace H, eval x (polar (geometric F) d)≠0) →
      (∀ a∈A, ∀ x∈J, eval x (polar (geometric F) a)=0) →
      let O := quadricEndpointOpen (geometric F) A (baseSpace H) 4
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k (10+10) ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) (if J=baseSpace H then 35 else 10) b := by
  classical
  obtain ⟨a,rows⟩ := QuadricRegularFactor.single_factor_nonopposite
  obtain ⟨a₀,normalRows⟩ := QuadricRegularFactor.normal_factor_nonopposite gauss
  obtain ⟨b,lift⟩ := fitsFifth_scalarPiece_surjectivePullback 10 10 (max a a₀)
  refine ⟨b,?_⟩
  intro k _ _ _ _ _ size F hom full H U A T flag width rd jd pos factor O ψ nt
  obtain ⟨f,ft,nf,sub,mask⟩ := quadricGroundAnyFactorHyperplane hom full flag width rd jd factor
  obtain ⟨D,ground⟩ := normalFlag_ground_of_span hom flag
  have wu : finrank k U=7 := by rw [baseSpace_finrank] at width;omega
  obtain ⟨E,M,B,C,sym,rank,bh,_,span,hyper,model,pair,radical⟩ :=
    normalFlag_quadricBlockFrame_radical (N:=7) hom ground wu
  let L := E.trans (splitEndpointCoordinates k 7 3).symm
  let J := L.symm
  let G := linearPullback J.toLinearMap F
  let ι := algebraMap k (Alg k)
  have eq : F=linearPullback L.toLinearMap G := frame_inverse_pullback L F
  have eff : effective G=10 := le_antisymm (effective_le_variables G) (full.symm.le.trans (eq ▸ effective_pullback_le_effective L.toLinearMap G))
  have inv (x : Vec k 7) (t : Vec k 3) : J (Fin.append x t)=E.symm (x,t) := by
    change E.symm ((splitEndpointCoordinates k 7 3) ((splitEndpointCoordinates k 7 3).symm (x,t)))=_
    rw [LinearEquiv.apply_symm_apply]
  have std (x t) : eval (Fin.append x t) G=quadricZeroCentreModel M B (fun u ↦ eval u C) x t := by
    rw [show G=_ from rfl,eval_linearPullback,show J.toLinearMap _=E.symm (x,t) from inv x t,model]
  let l := f.comp (E.symm.toLinearMap.comp (LinearMap.inr k (Vec k 7) (Vec k 3)))
  have normal (t : Vec k 3) : l t=f (E.symm (0,t)) := rfl
  have coords (v) : f v=l (E v).2 := by
    have kill : f (E.symm ((E v).1,0))=0 := sub ((span _).mpr (by simp))
    have decomp : E.symm ((E v).1,0)+E.symm (0,(E v).2)=v := by
      rw [←map_add];simp
    calc
      f v = f (E.symm ((E v).1,0)+E.symm (0,(E v).2)) := congrArg f decomp.symm
      _ = l (E v).2 := by rw [map_add,kill,zero_add,normal]
  have positive (off : T≠baseSpace H) : ∃ z : Vec k 2,l (flagTailLift z)≠0 := by
    by_contra! van
    apply off
    rw [←ft]
    apply congrArg baseSpace
    apply Eq.symm
    apply Submodule.eq_of_le_of_finrank_eq _ (by
      have h := flag.2.2.1
      rw [baseSpace_finrank] at h
      rw [←ft,baseSpace_finrank] at jd
      omega)
    intro v hv
    have y := (hyper v).mp hv
    have recover : flagTailLift (Fin.tail (E v).2)=(E v).2 := by
      funext i;cases i using Fin.cases with
      | zero => simpa [flagTailLift] using y.symm
      | succ i => simp [flagTailLift,Fin.tail]
    exact (coords v).trans (recover ▸ van (Fin.tail (E v).2))
  have nl : l≠0 := fun e ↦ nf (LinearMap.ext fun v ↦ (coords v).trans (DFunLike.congr_fun e _))
  have common (c : Vec k 7) (mc : M *ᵥ c=0) (t : Vec k 3) (lt : l t=0) :
      c ⬝ᵥ quadricZeroCentreOutputs B t=0 := by
    have ra := groundHessian_mem_radical hom flag ((span (E.symm (c,0))).mpr (by simp)) (radical c mc)
    have mt : E.symm (0,t)∈f.ker := lt
    have jt : extendVec ι (E.symm (0,t))∈T := ft ▸ Submodule.subset_span ⟨_,mt,rfl⟩
    rw [←pair]
    apply (map_eq_zero ι).mp
    rw [evalPolar_extension]
    exact factor _ ra _ jt
  obtain ⟨L₁,kill,out⟩ := QuadricRegularFactor.coordinates_of_common_zero M sym rank B bh
    (quadricZeroCentre_tangentEssential_of_effective size G (homogeneous_linearPullback _ hom) eff M sym B _ std) l nl common
  let Q := {y : Vec k 10 | (back (m:=7) (n:=3) y : Vec k 3) 0≠0 ∧ l (back (m:=7) y)≠0}
  let c : ℝ := if T=baseSpace H then 35 else 10
  let keep := fun (_ _ : Vec k 10) (a r : k) ↦ a*r*(a+r)≠0
  have table : fitsFifth (fun z ↦ scalarPiece ψ G Q keep (front z) (back z)) c (max a a₀) := by
    by_cases same : T=baseSpace H
    · have kh : f.ker=H := by
        exact (show planeFieldPoints k (baseSpace f.ker)=f.ker from planeFieldPoints_extension f.ker).symm.trans
          ((congrArg (planeFieldPoints k) (ft.trans same)).trans (planeFieldPoints_extension H))
      have normalTest (t : Vec k 3) : l t=0 ↔ t 0=0 := by
        change E.symm (0,t)∈f.ker ↔ _
        rw [kh,hyper,E.apply_symm_apply]
      have rankB := blockOutput_positive hom ground (normalFlag_positive_ground hom ground.2.1 pos) E B span hyper pair
      dsimp only [c]
      rw [ite_eq_left same]
      exact (normalRows k size G (homogeneous_linearPullback _ hom) eff M sym rank B bh rankB _ std l L₁ nl normalTest kill out ψ nt).enlarge (le_max_right ..)
    · dsimp only [c]
      rw [ite_eq_right same]
      exact (rows k size G (homogeneous_linearPullback _ hom) eff M sym rank B bh _ std l L₁ (positive same) kill out ψ nt).enlarge (le_max_left ..)
  have cp : 0≤c := by dsimp [c];split <;> norm_num
  have lifted := lift k L.toLinearMap L.surjective ψ nt G Q ∅ keep c cp (by simpa using table)
  have grid : {x | geomGrid O x}=L ⁻¹' Q := by
    rw [mask]
    ext v
    have tail : back (m:=7) (L v)=(E v).2 := by
      funext i; exact Fin.append_right ..
    change (v∉H ∧ f v≠0) ↔ (back (m:=7) (L v)) 0≠0 ∧ l (back (m:=7) (L v))≠0
    rw [tail,coords,hyper]
  rw [grid]
  apply lifted.of_norm_le
  intro z
  rw [←eq]
  by_cases gone : geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) <;> simp [gone,keep]

end DimensionGrowth
