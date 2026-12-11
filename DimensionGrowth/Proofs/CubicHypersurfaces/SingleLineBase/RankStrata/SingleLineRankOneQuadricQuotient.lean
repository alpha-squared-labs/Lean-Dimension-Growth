/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneQuadricPolars
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeNormalResidueQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularConeGenerators
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernarySectionHessian

/-! The coefficient space of any four-normal, four-output cubic is a
maximal linear singular space under the codimension-three hypothesis.
Vertex translation and independence of the quadrics therefore recover
the full eight effective coordinates over the original finite field. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineRankOneQuadric
variable {k : Type} [Field k] {n : ℕ}

def presentation (F : Poly k n) : Prop :=
  ∃ (G : Poly k 4) (hg : G.IsHomogeneous 3), (normal G hg).hasModel F

theorem fourNormal_effective [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
    {F : Poly k n} (hom : F.IsHomogeneous 3) (M : NormalForms k 4 4) (model : M.hasModel F)
    {d : ℕ} (sing : affineDim (singularCone F)=d) (cod : d+4=n) : effective F=8 := by
  obtain ⟨L,onto,values⟩ := model
  let T := (LinearMap.snd k (Vec k 4) (Vec k 4)).comp L
  have surT : Function.Surjective T := Prod.snd_surjective.comp onto
  have free := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surT,finrank_top,finrank_fin_fun,finrank_fin_fun] at free
  change 4+finrank k T.ker=n at free
  have inside (v : Vec k n) (hv : v∈vertex F) : v∈T.ker := by
    have kernel : v∈(cubicHessianMap F).ker := (cubicHessianMap_ker hom).symm ▸ hv
    have matrix : hessian F v=0 := (cubicHessianMap_apply hom v).symm.trans kernel
    have twice := cubicHessian_mul_self hom v
    rw [matrix,zero_mulVec] at twice
    have zero : gradientAt F v=0 := (smul_eq_zero.mp twice.symm).resolve_left (NeZero.ne (2:k))
    by_contra out
    have inc : ((T.ker⊔k ∙ v : Submodule k (Vec k n)) : Set _)⊆singularCone F := by
      intro x hx
      obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
      have su := M.singular_of_normalZero L values u hu
      have grad : gradientAt F (u+a • v)=0 := by
        rw [cubicGradient_add hom,cubicGradient_smul hom,zero,mulVec_smul,cubicHessian_mul_swap hom u v,
          matrix,zero_mulVec,smul_zero,smul_zero,add_zero,add_zero]
        exact funext su.2
      have all (i) : eval (u+a • v) (pderiv i F)=0 := congrFun grad i
      have euler := congrArg (eval (u+a • v)) hom.sum_X_mul_pderiv
      simp only [map_sum,map_mul,all,mul_zero,Finset.sum_const_zero,nsmul_eq_mul,Nat.cast_ofNat,map_ofNat] at euler
      exact ⟨(mul_eq_zero.mp euler.symm).resolve_left (NeZero.ne (3:k)),all⟩
    have cap := affineDim_mono inc
    rw [subspace_affineDim,Submodule.finrank_sup_span_singleton out,sing] at cap
    have bound : finrank k T.ker+1≤d := by exact_mod_cast cap
    omega
  let A := Fintype.linearCombination k (fun i ↦ pderiv i F)
  have equal : A.ker=L.ker := by
    ext x
    constructor
    · intro hx
      have norm : (L x).2=0 := inside x hx
      have pol := normalModel_freePolar M L values x norm
      rw [show polar F x=0 from hx] at pol
      have vanish : (Fintype.linearCombination k M.outputs) (L x).1=0 := by
        apply MvPolynomial.funext
        intro y
        obtain ⟨z,h⟩ := onto (0,y)
        have v := congrArg (eval z) pol
        rw [map_zero,eval_linearPullback] at v
        change 0=eval (L z).2 _ at v
        rw [h] at v
        exact v.symm.trans (map_zero _).symm
      exact Prod.ext (M.independent.fintypeLinearCombination_injective (vanish.trans (map_zero _).symm)) norm
    · intro hx
      have zero : L x=0 := hx
      change polar F x=0
      rw [normalModel_freePolar M L values x (by rw [zero];rfl),zero]
      simp
  have dim : effective F+finrank k A.ker=n := (vertex_kernel_rank F).2
  rw [equal] at dim
  have rk := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_prod,finrank_fin_fun,finrank_fin_fun] at rk
  exact Nat.add_right_cancel (show effective F+finrank k L.ker=8+finrank k L.ker from dim.trans rk.symm)

/-- The quotient and both maps on the original coordinates are defined
over the finite field. Its retained rank-one standard presentation may
still require an extension of that field. -/
theorem residueQuotient [Fintype k] {F : Poly k n} (char : 3<ringChar k)
    (geo : geoForm 3 F) (cod : singularCodim F 3) (model : presentation (geometric F)) :
    effective F=8 ∧ ∃ (W : Poly k 8) (P : Vec k n →ₗ[k] Vec k 8),Function.Surjective P ∧
      F=linearPullback P W ∧ geoForm 3 W ∧ presentation (geometric W) := by
  have nz (i : ℕ) (lo : 0 < i) (hi : i≤3) : (i:k)≠0 := fun z ↦
    (hi.trans_lt char).not_ge (Nat.le_of_dvd lo ((ringChar.spec k i).mp z))
  let : NeZero (2:Alg k) := ⟨by simpa only [Nat.cast_ofNat,map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (nz 2 (by decide) (by decide))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [Nat.cast_ofNat,map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (nz 3 (by decide) (by decide))⟩
  obtain ⟨G,hg,L,onto,values⟩ := model
  let M := normal G hg
  obtain ⟨d,dim,ar⟩ := cod
  have eff := fourNormal_effective (geo.1.map _) M ⟨L,onto,values⟩ dim (by omega)
  have every (W : Poly (Alg k) 8) (m : M.hasModel W) : effective W=8 := by
    obtain ⟨J,sj,eq⟩ := m
    have rk : finrank (Alg k) (Vec (Alg k) 8)=finrank (Alg k) (Vec (Alg k) 4 × Vec (Alg k) 4) := by simp [finrank_prod]
    let E := LinearEquiv.ofBijective J ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rk).mpr sj,sj⟩
    let R := E.symm.toLinearMap.comp L
    have h (x) : eval x (geometric F)=eval (R x) W := by
      rw [eq]
      rw [show J (R x)=L x from E.apply_symm_apply _]
      exact values x
    exact (surjectiveQuotient_effective R (E.symm.surjective.comp onto) h).symm.trans eff
  obtain ⟨rk,W,P,sp,eq,gw,N,has,nh⟩ := normalForms_residueQuotient (fun A ↦ A=M)
    (fun _ W equal has _ ↦ every W (equal ▸ has)) char geo ⟨M,⟨L,onto,values⟩,rfl⟩
  subst N
  exact ⟨rk,W,P,sp,eq,gw,G,hg,has⟩

end DimensionGrowth.SingleLineRankOneQuadric
