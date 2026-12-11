/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinarySmallSlopes
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldPlaneFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagNormal
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! The possible doubled direction and the radial base are both covered
by one proper original hyperplane section. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

def nineBinarySlopeModels {K : Type} [Field K] (F : Poly K 12) (L : Vec K 12 →ₗ[K] Vec K 9)
    (σ : Equiv.Perm (Fin 9)) (P : Point K 2 → Poly K 5) : Prop :=
  ∀ t,∀ b : Basis (Fin 11) K (nineBinarySlopeSpace L σ t.rep),∃ E : Vec K 11 →ₗ[K] Vec K 6,
    Function.Surjective E ∧ (∀ x,nineBinaryLight σ (L (frameEmbedding b x))=E x 1 • t.rep) ∧
    linearPullback (frameEmbedding b) F=linearPullback E (binarySlopeForm 0 2 (P t))

private theorem doubleMember {K : Type} [Field K] (F : Poly K 12) (L : Vec K 12 →ₗ[K] Vec K 9)
    (onto : Function.Surjective L) (σ : Equiv.Perm (Fin 9)) (P : Point K 2 → Poly K 5)
    (model : nineBinarySlopeModels F L σ P) (t : Point K 2) (twice : X (0:Fin 5)^2∣P t) :
    nineBinarySlopeSpace L σ t.rep ∈ binaryDoubleSections F ((nineBinaryLight σ).comp L).ker := by
  let U := nineBinarySlopeSpace L σ t.rep
  let S := ((nineBinaryLight σ).comp L).ker
  have dim := nineBinarySlopeSpace_finrank L onto σ t.rep_ne_zero
  let b := Module.finBasisOfFinrankEq K U dim
  obtain ⟨E,_,scal,form⟩ := model t b
  have sub : S≤U := by
    intro z hz
    change nineBinaryLight σ (L z)∈K ∙ t.rep
    rw [show nineBinaryLight σ (L z)=0 from hz]
    exact Submodule.zero_mem _
  have image : LinearMap.range (frameEmbedding b)=U := by
    ext z
    exact ⟨fun ⟨x,eq⟩ ↦ eq ▸ (b.equivFun.symm x).property,fun hz ↦
      ⟨b.equivFun ⟨z,hz⟩,by simp [frameEmbedding]⟩⟩
  obtain ⟨Q,fac⟩ := twice
  have factor : binarySlopeForm 0 2 (P t)=(X 1 : Poly K 6)^2*(X 0+rename Fin.succ Q) := by
    simp [binarySlopeForm,fac,mul_add]
  rw [factor,map_mul,map_pow] at form
  refine ⟨by omega,sub,?_⟩
  intro z hz
  let x := b.equivFun ⟨z,sub hz⟩
  have zx : frameEmbedding b x=z := by simp [frameEmbedding,x]
  have zero : nineBinaryLight σ (L z)=0 := hz
  have s := scal x
  rw [zx,zero] at s
  have es : E x 1=0 := (smul_eq_zero.mp s.symm).resolve_right t.rep_ne_zero
  have vl : eval x (linearPullback E (X 1))=0 := by rw [eval_linearPullback,eval_X,es]
  have sing : x∈singularCone (linearPullback (frameEmbedding b) F) := by
    rw [form]
    exact ⟨by simp [vl],fun i ↦ by simp [pow_two,vl]⟩
  have pair := (singular_linearPullback_iff (frameEmbedding b) F x).mp sing
  rw [zx,image] at pair
  exact pair

private theorem rationalWitness {K : Type} [Field K] [Infinite K] {n : ℕ} {F : Poly K n}
    (S : Submodule K (Vec K n)) (dim : affineDim (singularCone (geometric F))<(finrank K S : WithBot ℕ∞)) :
    ∃ z∈S,z∉singularCone F := by
  by_contra! all
  have sub : (baseSpace S : Set _)⊆singularCone (geometric F) := by
    intro z hz
    refine ⟨baseSpace_vanishesOn S F (fun v hv ↦ (all v hv).1) z hz,?_⟩
    intro i
    change eval z (pderiv i (map (algebraMap K (Alg K)) F))=0
    rw [pderiv_map]
    exact baseSpace_vanishesOn S (pderiv i F) (fun v hv ↦ (all v hv).2 i) z hz
  have le := affineDim_mono sub
  rw [subspace_affineDim,baseSpace_finrank] at le
  exact dim.not_ge le

/-- A single original rational hyperplane covers the common radial base
and every direction at which the cubic has a double radial factor. -/
theorem nineBinary_exceptionalHyperplane {K : Type} [Field K] [Infinite K] {F : Poly K 12}
    (cod : singularCodim F 3) (L : Vec K 12 →ₗ[K] Vec K 9) (onto : Function.Surjective L)
    (σ : Equiv.Perm (Fin 9)) (P : Point K 2 → Poly K 5) (model : nineBinarySlopeModels F L σ P) :
    ∃ U : Submodule K (Vec K 12),finrank K U=11 ∧ ((nineBinaryLight σ).comp L).ker≤U ∧
      ∀ t : Point K 2,X (0:Fin 5)^2∣P t → nineBinarySlopeSpace L σ t.rep=U := by
  classical
  let D := (nineBinaryLight σ).comp L
  have sur : Function.Surjective D := by
    intro t
    obtain ⟨x,eq⟩ := onto (nineBinaryCoordinates σ t 0 0)
    refine ⟨x,?_⟩
    change nineBinaryLight σ (L x)=t
    rw [eq]
    funext j
    change (Fin.append (Fin.append t (0 : Vec K 4)) (0 : Vec K 3)) (σ.symm (σ ((j.castAdd 4).castAdd 3)))=t j
    simp
  have rank := D.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
  obtain ⟨e,dimension,rel⟩ := cod
  have dimS : finrank K D.ker=10 := by omega
  obtain ⟨z,zs,nonsing⟩ := rationalWitness (F:=F) D.ker (by rw [dimension,dimS]; exact_mod_cast (show e<10 by omega))
  by_cases existsBad : ∃ t : Point K 2,X (0:Fin 5)^2∣P t
  · obtain ⟨t,ht⟩ := existsBad
    have base := doubleMember F L onto σ P model t ht
    have on := (base.2.2 z zs).1
    have nonzero : gradientAt F z≠0 := fun eq ↦ nonsing ⟨on,fun i ↦ congrFun eq i⟩
    let H := (dotProductEquiv K _ (gradientAt F z)).ker
    have h := (dotProductEquiv K _ (gradientAt F z)).finrank_ker_add_one_of_ne_zero
      ((dotProductEquiv K _).map_ne_zero_iff.mpr nonzero)
    rw [finrank_fin_fun] at h
    have unique (W : Submodule K (Vec K 12)) (tangent : W∈binaryDoubleSections F D.ker) : W=H := by
      apply Submodule.eq_of_le_of_finrank_eq
      · intro v hv
        change gradientAt F z ⬝ᵥ v=0
        exact (dotProduct_comm ..).trans ((tangent.2.2 z zs).2 v hv)
      · change finrank K W=finrank K (dotProductEquiv K _ (gradientAt F z)).ker
        have dim := tangent.1
        omega
    exact ⟨_,nineBinarySlopeSpace_finrank L onto σ t.rep_ne_zero,base.2.1,fun s hs ↦
      (unique _ (doubleMember F L onto σ P model s hs)).trans (unique _ base).symm⟩
  · let v : Vec K 2 := Pi.single (0:Fin 2) (1:K)
    have nv : v≠0 := by simp [v]
    refine ⟨_,nineBinarySlopeSpace_finrank L onto σ nv,fun x hx ↦ ?_,fun t ht ↦ (existsBad ⟨t,ht⟩).elim⟩
    change D x∈K ∙ v
    rw [show D x=0 from hx]
    exact Submodule.zero_mem _

private theorem originalHyperplaneCount (K : Type) [Field K] [NumberField K] : ∃ C>(0:ℝ),
    ∀ (F : Poly K 12) (U : Submodule K (Vec K 12)),geoForm 3 F → finrank K U=11 → ∀ B≥(1:ℝ),
      CardBound (atHeight (hypersurface F ∩ linearPoints U) B) (C*B^10) := by
  obtain ⟨c,pc,count⟩ := properCubicSection_height_count K 9 1
  refine ⟨c,pc,?_⟩
  intro F U g rank B unit
  obtain ⟨a,na,ker,_⟩ := hyperplane_normal_height U (by omega)
  let P := linForm a
  have hp : P.IsHomogeneous 1 := IsHomogeneous.sum _ _ 1 (fun i _ ↦ isHomogeneous_C_mul_X (a i) i)
  have np : P≠0 := by
    intro z
    apply na
    funext j
    have zero := congrArg (eval (Pi.single j (1:K))) z
    simpa [P,linForm,Pi.single_apply] using zero
  have ne : geometric P≠0 := (map_ne_zero_iff _ (map_injective _ (algebraMap K (Alg K)).injective)).mpr np
  have hg : (geometric F).IsHomogeneous 3 := g.1.map _
  have hQ : (geometric P).IsHomogeneous 1 := hp.map _
  have proper : ¬geometric F∣geometric P := by
    intro dv
    have deg := totalDegree_le_of_dvd_of_isDomain dv ne
    rw [hQ.totalDegree ne,hg.totalDegree g.2.ne_zero] at deg
    omega
  apply (count _ _ 1 hg g.2 hQ (by decide) (by decide) proper B unit).subset
  rintro p ⟨⟨on,inU⟩,hB⟩
  have eq : eval p.rep P=0 := by
    have ku : p.rep∈(dotProductEquiv K _ a).ker := ker ▸ inU
    simpa [P,linForm,dotProduct] using (show a ⬝ᵥ p.rep=0 from ku)
  refine ⟨⟨?_,?_⟩,hB⟩
  · exact (MvPolynomial.map_eval _ p.rep F).symm.trans ((show eval p.rep F=0 from on) ▸ map_zero _)
  · exact (MvPolynomial.map_eval _ p.rep P).symm.trans (eq ▸ map_zero _)

/-- The whole doubled-slope exception and the common base cost O_K(B^10)
at original projective height, regardless of the exceptional slope height. -/
theorem nineBinary_exceptionalPointCount (K : Type) [Field K] [NumberField K] :
    ∃ C>(0:ℝ),∀ (F : Poly K 12) (L : Vec K 12 →ₗ[K] Vec K 9) (σ : Equiv.Perm (Fin 9))
      (P : Point K 2 → Poly K 5),geoForm 3 F → singularCodim F 3 → Function.Surjective L →
      nineBinarySlopeModels F L σ P → ∀ B≥(1:ℝ),CardBound {q∈atHeight (hypersurface F) B |
        nineBinaryLight σ (L q.rep)=0 ∨ ∃ t : Point K 2,X (0:Fin 5)^2∣P t ∧ q.rep∈nineBinarySlopeSpace L σ t.rep}
          (C*B^10) := by
  obtain ⟨c,pc,count⟩ := originalHyperplaneCount K
  refine ⟨c,pc,?_⟩
  intro F L σ P geo cod onto model B unit
  obtain ⟨U,dim,base,doubled⟩ := nineBinary_exceptionalHyperplane cod L onto σ P model
  apply (count F U geo dim B unit).subset
  rintro q ⟨⟨on,height⟩,case⟩
  refine ⟨⟨on,?_⟩,height⟩
  rcases case with zero|⟨t,twice,hit⟩
  · exact base zero
  · exact doubled t twice ▸ hit

/-- All small light directions of the given binary quotient, including
the zero vector and the possible doubled direction, satisfy the sharp
original projective estimate; the exponent contains no epsilon. -/
theorem nineBinary_originalAllSmallSlopes (pub : Claim.publishedCounting) (quad : Claim.quadrics)
    (K : Type) [Field K] [NumberField K] : ∃ C>(0:ℝ),∀ (F : Poly K 12) (G : Poly K 9)
      (L : Vec K 12 →ₗ[K] Vec K 9) (w : Vec ℝ 9) (σ : Equiv.Perm (Fin 9)),geoForm 3 F → singularCodim F 3 →
      Function.Surjective L → (∀ x,eval x F=eval (L x) G) → G.IsHomogeneous 3 → effective G=9 →
      normalWeights G w → (∀ i : Fin 3,1/2<w (σ (Fin.natAdd 6 i))) → nineBinaryHeavyPartials G σ →
      ∀ B≥(2:ℝ), CardBound {q∈atHeight (hypersurface F) B | Height.mulHeight (nineBinaryLight σ (L q.rep))≤2*B^(1/8:ℝ)}
        (C*B^10) := by
  obtain ⟨c,pc,regular⟩ := nineBinary_originalSmallSlopes pub quad K
  obtain ⟨e,pe,exceptional⟩ := nineBinary_exceptionalPointCount K
  refine ⟨c+e,add_pos pc pe,?_⟩
  intro F G L w σ geo cod sur original hom rank weights high binary B big
  have one : 1≤B := by linarith
  obtain ⟨P,_,model,small⟩ := regular F G L w σ sur original hom rank weights high binary
  have joined := (small B big).union (exceptional F L σ P geo cod sur model B one)
  apply (joined.weaken ?_).subset
  · rintro q ⟨qF,low⟩
    let x := nineBinaryLight σ (L q.rep)
    by_cases nx : x=0
    · exact Or.inr ⟨qF,Or.inl nx⟩
    let t := Projectivization.mk K x nx
    obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep K x nx
    change (a:K) • x=t.rep at rep
    have on : q.rep∈nineBinarySlopeSpace L σ t.rep := by
      change x∈K ∙ t.rep
      exact Submodule.mem_span_singleton.mpr ⟨(a:K)⁻¹,by rw [← rep,inv_smul_smul₀ a.ne_zero]⟩
    by_cases twice : X (0:Fin 5)^2∣P t
    · exact Or.inr ⟨qF,Or.inr ⟨t,twice,on⟩⟩
    · exact Or.inl ⟨qF,t,(Projectivization.mulHeight_mk _).trans_le low,twice,nx,on⟩
  · have le : B^(39/4:ℝ)≤B^10 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left le pc.le) le_rfl

end DimensionGrowth
