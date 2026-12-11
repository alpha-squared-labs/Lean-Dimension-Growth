/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoPencil
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixPencilRadicalRanks

/-! In the projective six-space of the cubic sevenfold classification the tangent pencil has seven
coordinates before quotienting the vertex. A large common isotropic space
would itself give a maximal linear singular component. Applied to the sum
of two maximal kernels, this both bounds the common radical and rules out
generic rank three without a splitting theorem for bundles on the line. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Every simultaneous isotropic space of vector dimension at least five
lifts to a maximal linear singular component in the original nine coordinates. -/
theorem sevenfold_pencil_isotropicLinear {K : Type} [Field K] [CharZero K] {F : Poly K 9}
    (hom : F.IsHomogeneous 3) (sing : affineDim (singularCone (geometric F))=5)
    (P : Pencil (Alg K) 7) (model : P.hasModel (geometric F)) (W : Submodule (Alg K) (Vec (Alg K) 7))
    (width : 5≤finrank (Alg K) W) (isotropic : ∀ t w, w∈W → quad (P.matrix t) w=0) :
    spanCase F 4 := by
  let k := Alg K
  have geoHom : (geometric F).IsHomogeneous 3 := hom.map _
  obtain ⟨R,onto,values⟩ := model
  obtain ⟨J,right⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let L := J.comp (LinearMap.inl k (Vec k 7) (Vec k 2))
  have lifts (w : Vec k 7) : R (L w)=(w,0) := DFunLike.congr_fun right (w,0)
  have inj : Function.Injective L := fun u v eq ↦ congrArg Prod.fst ((lifts u).symm.trans ((congrArg R eq).trans (lifts v)))
  let S := W.map L
  have dim : finrank k S=finrank k W := (Submodule.equivMapOfInjective L inj W).finrank_eq.symm
  have inc : (S:Set (Vec k 9))⊆singularCone (geometric F) := by
    rintro _ ⟨w,hw,rfl⟩
    have normal := congrArg Prod.snd (lifts w)
    have pol (v : Vec k 9) : eval (L w) (polar (geometric F) v)=0 := by
      rw [P.model_tangentPolar geoHom R values normal,lifts]
      exact isotropic _ _ hw
    have zero : gradientAt (geometric F) (L w)=0 := funext fun i ↦ by
      simpa [polar,Pi.single_apply,gradientAt] using pol (Pi.single i 1)
    apply (cubicHessian_self_zero_iff geoHom _).mp
    rw [cubicHessian_mul_self geoHom,zero,smul_zero]
  have upper := (affineDim_mono inc).trans sing.le
  rw [subspace_affineDim] at upper
  have ds : finrank k S=5 := le_antisymm (by exact_mod_cast upper) (dim ▸ width)
  refine ⟨(S:Set (Vec k 9)),⟨⟨subspace_zeroLocus S,fun c x hx ↦ S.smul_mem c hx⟩,
    (subspaceIdeal_dimension S (d:=4) ds).1.2.1,inc,?_⟩,?_⟩
  · rw [subspace_affineDim,sing,ds]; rfl
  · rw [Submodule.span_eq,ds]

/-- With the linear-component branch removed, let r be the maximal
rank and f the dimension of the common radical in seven tangent
coordinates. Then r ≥ 4, 2r + f ≥ 10, and r + f ≤ 7. -/
theorem sevenfold_pencil_maximalRadicals {K : Type} [Field K] [CharZero K] {F : Poly K 9}
    (hom : F.IsHomogeneous 3) (sing : affineDim (singularCone (geometric F))=5) (nonlinear : ¬spanCase F 4)
    (P : Pencil (Alg K) 7) (model : P.hasModel (geometric F)) (minimum : P.minRank 3) :
    ∃ p : Vec (Alg K) 2, (∀ t,(P.matrix t).rank≤(P.matrix p).rank) ∧
      4≤(P.matrix p).rank ∧ 10≤2*(P.matrix p).rank+finrank (Alg K) P.commonRadical ∧
      (P.matrix p).rank+finrank (Alg K) P.commonRadical≤7 := by
  obtain ⟨p,q,indep,same,maximal⟩ := P.independentMaximalMembers minimum
  obtain ⟨inter,iso⟩ := P.maximalKernelPair p q indep same maximal
  let U := (P.matrix p).mulVecLin.ker
  let V := (P.matrix q).mulVecLin.ker
  have small : finrank (Alg K) (U ⊔ V : Submodule (Alg K) (Vec (Alg K) 7))<5 := lt_of_not_ge fun large ↦
    nonlinear (sevenfold_pencil_isotropicLinear hom sing P model _ large iso)
  have inc : P.commonRadical≤U := inter ▸ inf_le_left
  have dimInc := Submodule.finrank_mono inc
  have dp := (P.matrix p).mulVecLin.finrank_range_add_finrank_ker
  have dq := (P.matrix q).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at dp dq
  change (P.matrix p).rank+finrank (Alg K) U=7 at dp
  change (P.matrix q).rank+finrank (Alg K) V=7 at dq
  rw [←same] at dq
  have sum := Submodule.finrank_sup_add_finrank_inf_eq U V
  change U⊓V=P.commonRadical at inter
  rw [inter] at sum
  have np : p≠0 := fun h ↦ indep (by simp [h])
  have arithmetic {r a u v s : ℕ} (d₁ : r+u=7) (d₂ : r+v=7) (bound : s<5)
      (common : a≤u) (both : s+a=u+v) :
      10≤2*r+a ∧ r+a≤7 ∧ (r<4 → u≤a) := by omega
  obtain ⟨twice,total,equal⟩ := arithmetic dp dq small dimInc sum
  refine ⟨p,maximal,?_,twice,total⟩
  by_contra! low
  have eq := Submodule.eq_of_le_of_finrank_le inc (equal low)
  have regular : P.regularModRadical := ⟨p,np,fun x ↦ by
    change x∈U ↔ ∀ t,x∈(P.matrix t).mulVecLin.ker
    rw [←eq,Pencil.commonRadical,Submodule.mem_iInf]⟩
  obtain ⟨u,_,_,gain,_⟩ := P.regularModRadical_rankDrop (by decide : 0<3) minimum regular
  have := maximal u
  omega

end DimensionGrowth
