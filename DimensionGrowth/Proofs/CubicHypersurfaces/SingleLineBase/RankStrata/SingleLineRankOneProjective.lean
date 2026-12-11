/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOnePrimeBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneSpecialization
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixProjective

/-! The sharp projective count over every fixed number field follows from
the four finite-field Fourier rows on the descended endpoint. -/
public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SingleLineRankOneQuadric

private theorem scaledFamily {K : Type} [Field K] {n : ℕ} {F : Poly K n} {a : K}
    (geo : geoForm 3 F) (nz : a≠0) (family : singularCodim F 3 ∧ presentation (geometric F)) :
    singularCodim (a • F) 3 ∧ presentation (geometric (a • F)) := by
  let φ := algebraMap K (Alg K)
  have np : φ a≠0 := (map_ne_zero φ).mpr nz
  have scale : geometric (a • F)=C (φ a)*geometric F := by simp [geometric,φ,smul_eq_C_mul]
  have sing : singularCone (geometric (a • F))=singularCone (geometric F) := by
    rw [scale]
    ext x
    simp [singularCone,np]
  refine ⟨?_,?_⟩
  · obtain ⟨d,dim,fit⟩ := family.1
    exact ⟨d,sing ▸ dim,fit⟩
  obtain ⟨s,root⟩ := IsAlgClosed.exists_pow_nat_eq (φ a) (by decide : 0<3)
  have ns : s≠0 := fun h ↦ np (by simpa [h] using root.symm)
  obtain ⟨G,cubic,L,onto,values⟩ := family.2
  let M := L.comp (s • LinearMap.id)
  refine ⟨G,cubic,M,?_,?_⟩
  · intro z
    obtain ⟨x,hx⟩ := onto z
    exact ⟨s⁻¹ • x,show L (s • s⁻¹ • x)=z from by rw [smul_inv_smul₀ ns,hx]⟩
  · intro x
    have val : eval x (geometric (a • F))=eval (s • x) (geometric F) := by
      have homog : (geometric F).IsHomogeneous 3 := geo.1.map φ
      rw [scale,homog.eval_smul,root,eval_mul,eval_C]
    exact val.trans (values (s • x))

theorem sharpOfOriginalRows (good : Claim.goodReduction)
    (arith : ∀ n, OriginalRows (fun _ _ _ F ↦ presentation (geometric F)) n) :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),sharp K n (fun F _ ↦ singularCodim F 3 ∧ presentation (geometric F)) := by
  intro K _ _ n
  by_cases hn : 8≤n
  · obtain ⟨c,cp,p,T,box⟩ := primeBox (fun _ _ _ F ↦ presentation (geometric F)) K n hn (arith n)
    let family (k : Type) [Field k] (F : Poly k n) := singularCodim F 3 ∧ presentation (geometric F)
    apply sharp_of_scaledIntegralBoxes K n (family K) scaledFamily
    exact cubicIntegralBox_of_residueEstimate good K n p family (3/4) (5/4) (by norm_num) (by norm_num)
      (reductionCertificate K n) ⟨c,cp,T,fun B hi I J small big apart F hom nz char geo h ↦ box B hi I J small big apart F hom nz char geo ⟨h.1,h.2,h.2⟩⟩
  · refine ⟨1,zero_lt_one,?_⟩
    rintro F geo B two ⟨_,G,cubic,L,onto,_⟩
    have dim := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_prod,finrank_fin_fun,finrank_fin_fun] at dim
    omega

end DimensionGrowth.SingleLineRankOneQuadric
